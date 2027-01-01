module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyBandThrough

/-! The two paths from one nested cup to the outside front of a band (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

variable {Cat ws W} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X W passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X W passes ρ c y


variable {ps : List (ℕ × Bool)} {i₁ i₂ b : CExpr P.R.signature} {turn : ℕ × ℕ → ℕ → Prop}
  {p : ℕ × Bool}

local notation "𝐞" => FeedsTurn T code act inProgram outP X W passes ρ c y turn
local notation "𝐂" => CExpr.tensor (CExpr.identity (S := P.R.signature) p) (Cat.cupPorts ws ps)
local notation "𝐈" => CExpr.tensor i₁ i₂
local notation "𝐭" => CExpr.tensor i₁ (.tensor b i₂)
local notation "𝐫" => CExpr.tensor b i₂
local notation "𝐖" => CExpr.comp (𝐂) (.comp (𝐈) (𝐭))
local notation "𝐠" => topCL code act inProgram outP b
  ((y.drop (vb + nVars (𝐂) + nVars (𝐈))).take (nVars b)) (permLift (outP i₂) l)
local notation "𝐣" => (T.word (inLettersC X W i₁)
  (permLift (inProgram i₁) (permLift (outP (𝐫)) l)))[j]?

/-- Pass through the first pair of identity arms. -/
private theorem bandGate_pass (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (h0 : (portWordAt W p).length = 0) (hf : OccFree (𝐈) = true)
    (he : ∀ t, runSrc W (𝐈) t = runTgt W (𝐈) t)
    {n : ℕ} (hn : n < (runTgt W (𝐈) (o + leafCount (𝐂))).length)
    {a u : ℕ × ℕ} (ha : ((runTgt W (Cat.cupPorts ws ps) (o+1)).map Prod.fst)[n]? = some a)
    (hu : 𝐰 u a 1) :
    ∃ d, ((runTgt W (𝐈) (o + leafCount (𝐂))).map Prod.fst)[n]? = some d ∧ 𝐰 u d 1 := by
  have hm : n < ((runTgt W (𝐈) (o + leafCount (𝐂))).map Prod.fst).length := by
    rwa [List.length_map]
  have hd := List.getElem?_eq_getElem hm
  have ha' : ((runTgt W (𝐂) o).map Prod.fst)[n]? = some a := by
    simpa only [runTgt, leafCount, h0, lettersAt, List.range_zero, List.map_nil, List.nil_append] using ha
  have hh := h.here ha' (by rw [runSrc, he]; exact hd :
    ((runSrc W (.comp (𝐈) (𝐭)) (o + leafCount (𝐂))).map Prod.fst)[n]? = some _)
  rw [srcMoves, movesPerm_srcMoves_occFree T code act inProgram outP X W hact (𝐈) hf] at hh
  exact ⟨_, hd, by simpa only [mul_one] using hu.trans hh⟩

/-- Both ends of one letter in an arbitrary band. Only the left arm passes the
inside disc, at its own lifted letter. -/
theorem WireBands.bandGate (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (h0 : (portWordAt W p).length = 0) (hp : ∀ u ∈ ps, (portWordAt W u).length = 1)
    (hfree₁ : OccFree i₁ = true) (hfree₂ : OccFree i₂ = true)
    (heq₁ : ∀ t, runSrc W i₁ t = runTgt W i₁ t) (heq₂ : ∀ t, runSrc W i₂ t = runTgt W i₂ t)
    (hlen : inLen W i₁ = ps.length) (ht₁ : ∀ t, (runTgt W i₁ t).length = ps.length)
    (ht₂ : ∀ t, (runTgt W i₂ t).length = ps.length)
    (hb : inLen W b = 0) (hb' : ∀ t, runSrc W b t = [])
    (hzero : nVars i₁ = 0) {fr : List ℕ} (hfr : FrontFeeds W (𝐞) (𝐖) o fr)
    {k : ℕ} (hk : ∀ t, (runTgt W b t).length = k)
    (j : ℕ) (hj : j < ps.length) :
    (∃ w, 𝐰 (o + 1 + 2*j, 0) w (moveAtOpt (𝐠) (𝐣)) ∧ turn w (fr.getD j 0)) ∧
      (∃ w, 𝐰 (o + 1 + 2*j, 0) w 1 ∧ turn w (fr.getD (ps.length + k + (ps.length-1-j)) 0)) := by
  have hf : OccFree (𝐈) = true := by simp only [OccFree, hfree₁, hfree₂, Bool.and_true]
  have he (t : ℕ) : runSrc W (𝐈) t = runTgt W (𝐈) t := by rw [runSrc, runTgt, heq₁, heq₂]
  have hlenI : (runTgt W (𝐈) (o + leafCount (𝐂))).length = ps.length + ps.length := by
    rw [runTgt, List.length_append, ht₁, ht₂]
  obtain ⟨a, d, ha, hd, hL, hR⟩ := h.comp_left.tensor_right.bandCup hact hp j hj
  obtain ⟨u, hu, hl⟩ := bandGate_pass h hact h0 hf he (by rw [hlenI]; omega) ha hL
  obtain ⟨v, hv, hr⟩ := bandGate_pass h hact h0 hf he (by rw [hlenI]; omega) hd hR
  obtain ⟨⟨w, hw, fw⟩, ⟨w', hw', fw'⟩⟩ :=
    h.comp_right.bandEnds_zero hact hfree₁ hfree₂ heq₁ heq₂ hlen ht₁ ht₂ hb hb' hj
      (show ps.length-1-j < ps.length by omega) hu hv hfr.comp_right (hk _) hzero
  exact ⟨⟨w, by simpa only [leafCount, mul_one] using hl.trans hw, fw⟩,
    ⟨w', by simpa only [leafCount, mul_one] using hr.trans hw', fw'⟩⟩

end SymPlGH.Paper.Section14Record
