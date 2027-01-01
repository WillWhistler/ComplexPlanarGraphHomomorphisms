module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1Plus
public import SymPlGH.Paper.Section14Rule2Lemma
public import SymPlGH.Paper.Section14RecordPlusEntryRailValues
public import SymPlGH.Even.Direct.GateTyped
public import SymPlGH.Even.Direct.RecordSelectLayers
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPieces
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit

/-!
# Rule 2 at the wraps of the discs of `D⁺`: the value formula (Lemma 14.51, in the proof of Lemma 14.36)

A construction (C2) of the family of discs of `D⁺` with the empty port and no crossing (the wraps of a rotation by the
factors of `Y^∨`, and a cup inserted in a wrap) has the term
`(1_X ⊗ T_{Δ'} ⊗ 1_{X^∨}) ∘ (1_X ⊗ 1_{X^∨}) ∘ (1 ⊗ cup of X)`. For a string `X = x` of one letter its expansion is the
composite of the read cup of `x` beside the empty identity, the identities of `x x^∨` and the identities of the two
ends of the letter around the expansion of `Δ'`. Regrouping the first two maps as the gate of the letter, the value of
the disc at a station is `Ω` of the value of `Δ'` at the image of the station under the matching of the letter at its
right end (Lemma 14.51).

* `assocGateLabels`, `stationRow_assoc_rule2`: **the value of a disc whose term is `G₁`, then `G₂`, then the identities
  of the two ends of a letter around `Y`**, in the form of Rule 2 with the gate `G₁ ; G₂`;
* `plusRC`, `plusWrap1E`, `plusWrap1EM`: the read cup of a letter, the expansion of a wrap by one letter with the empty
  port, and its gate;
* `plusWrap1_expand`: **the expansion of a wrap (C2) by one letter with the empty port and no crossing**;
* `plusWrap1_rule2`: **the value of such a wrap in the form of Rule 2**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Assoc

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **The labels of the gate `G₁ ; G₂`** read off the labels of `G₁ ; (G₂ ; W)`: those of the two arms, with the list
at the new node that makes them consistent. -/
def assocGateLabels (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw) (W : Expr S Mw w)
    (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W))) :
    Expr.Labels R.Perms readers (Expr.comp G₁ G₂) :=
  (Expr.top G₂ μ.2.2.2.1 * act (nodeTwist T.σ Q Mw ρ) (Expr.top G₁ μ.2.1), μ.2.1, μ.2.2.2.1)

/-- **The labels of `(G₁ ; G₂) ; W`** read off the labels of `G₁ ; (G₂ ; W)`. -/
def assocLabels (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw) (W : Expr S Mw w)
    (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W))) :
    Expr.Labels R.Perms readers (Expr.comp (Expr.comp G₁ G₂) W) :=
  (Expr.top W μ.2.2.2.2 * act (nodeTwist T.σ Mw w ρ) (Expr.top (Expr.comp G₁ G₂)
      (assocGateLabels T readers act ρ G₁ G₂ W μ)),
    assocGateLabels T readers act ρ G₁ G₂ W μ, μ.2.2.2.2)

variable {ML T mat A readers hreaders act}

/-- The labels of the gate read off consistent labels are consistent. -/
theorem assocGateLabels_consistent (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw)
    (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G₁ G₂)
      (assocGateLabels T readers act ρ G₁ G₂ W μ) :=
  ⟨hc.1, hc.2.1.1, rfl⟩

/-- The regrouped labels of consistent labels are consistent. -/
theorem assocLabels_consistent (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw)
    (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp (Expr.comp G₁ G₂) W)
      (assocLabels T readers act ρ G₁ G₂ W μ) :=
  ⟨assocGateLabels_consistent ρ G₁ G₂ W μ hc, hc.2.1.2.1, rfl⟩

/-- **Regrouping a composite does not change its value at the lifts**, at consistent labels. -/
theorem typedVal_assoc (hA : TwistLaws R A act) (lin ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q)
    (G₂ : Expr S Q Mw) (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ)
    (h : R.Perms) (s : H) :
    T.typedVal laws mat A readers hreaders lin ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ h s =
      T.typedVal laws mat A readers hreaders lin ρ (Expr.comp (Expr.comp G₁ G₂) W)
        (assocLabels T readers act ρ G₁ G₂ W μ) h s := by
  rw [T.typedVal_comp hA lin ρ G₁ _ μ hc, T.typedVal_comp hA _ ρ G₂ W μ.2.2 hc.2.1,
    T.typedVal_comp hA lin ρ (Expr.comp G₁ G₂) W _ (assocLabels_consistent ρ G₁ G₂ W μ hc)]
  erw [T.typedVal_comp hA lin ρ G₁ G₂ _ (assocGateLabels_consistent ρ G₁ G₂ W μ hc), Matrix.mul_assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The value of a disc whose term is `G₁`, then `G₂`, then the identities of the two ends of a letter around `Y`**
(Lemma 14.51): at consistent labels, the letters of the front being lines, the value at the station `c` is `Ω` of the
value of `Y` at the image `c₂` of `c` under the matching of the letter at its right end, `Ω` the map of the wrap with
the gate `G₁ ; G₂` at the labels `assocGateLabels`. -/
theorem stationRow_assoc_rule2 (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {P Q uX wX : List (Fin n)} (fa da : Fin n) (G₁ : Expr S P Q) (G₂ : Expr S Q ([fa] ++ (uX ++ [da])))
    (Y : Expr S uX wX)
    (μ : Expr.Labels R.Perms readers
      (Expr.comp G₁ (Expr.comp G₂ (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor Y (Expr.id [da]))))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp G₁ (Expr.comp G₂ (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor Y (Expr.id [da]))))) μ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    stationRow ML T mat A readers hreaders ρ
        (Expr.comp G₁ (Expr.comp G₂ (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor Y (Expr.id [da]))))) μ
        ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (wrapFront_letters readers fa da i j tX htX) c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ (Expr.comp G₁ G₂)
          (assocGateLabels T readers act ρ G₁ G₂ _ μ) 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) (Expr.top Y μ.2.2.2.2.2.2.2.1) fa da uX i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) Y μ.2.2.2.2.2.2.2.1 tX htX c₂) := by
  have h := rule2 (ML := ML) hA hT ρ fa da (Expr.comp G₁ G₂) Y _
    (assocLabels_consistent ρ G₁ G₂ _ μ hc) i j tX htX hl c c₂ hc₂
  unfold stationRow at h ⊢
  rw [typedVal_assoc hA _ ρ G₁ G₂ _ μ hc]
  exact h

/-- **A linear map that is injective or zero on a subspace** does not vanish at a vector of the subspace exactly when
it does not vanish somewhere on the subspace and the vector is not zero. -/
theorem map_ne_zero_iff_of_injOn_or_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V] (Ω : V →ₗ[K] V)
    (Sp : Submodule K V) {y : V} (hy : y ∈ Sp)
    (hd : Set.InjOn Ω Sp ∨ ∀ z ∈ Sp, Ω z = 0) :
    Ω y ≠ 0 ↔ (∃ z ∈ Sp, Ω z ≠ 0) ∧ y ≠ 0 := by
  constructor
  · intro h
    exact ⟨⟨y, hy, h⟩, fun h0 => h (by rw [h0, map_zero])⟩
  · rintro ⟨⟨z, hz, hΩz⟩, hy0⟩
    rcases hd with hinj | hzero
    · intro h0
      exact hy0 (hinj hy Sp.zero_mem (h0.trans (map_zero Ω).symm))
    · exact absurd (hzero z hz) hΩz

end Assoc


/-! ## The range and the kill of a read cup -/

section ReadCup

open SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A read cup covers or kills the readers at its two ends** (Lemma 14.51, the cup of a numbered letter), read at
the slots `sf`, `sd` of the two letters of its output: covered when the slots read by the readers are `sf`, `sd` and
`sd = sf`, killed otherwise. -/
theorem readCupT_rangeO_or_kill {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hF : sd.val = sf.val → FactorProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (hK : sd.val ≠ sf.val → KillProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ) :
    (∃ Z : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) *
          (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ * Z) =
        R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val])) ∨
      R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) *
        R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ = 0 := by
  classical
  have hO : R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) =
      R.selAt laws [y, y'] (fun k => if k = 0 then sf.val else sd.val) :=
    selAtO_pair_some_some laws y y' sf.val sd.val
  have hU := R.unitOf_comp laws cupT _ ℓ hc
  rw [unitOf_readsOn laws [y, y'] ℓ.2.2 hc.2.1] at hU
  rw [hU, hO]
  have hm := R.selAt_mul laws [y, y'] (fun k => if k = 0 then sf.val else sd.val) (readsPos [y, y'] ℓ.2.2)
  by_cases hag : R.Agree [y, y'] (fun k => if k = 0 then sf.val else sd.val) (readsPos [y, y'] ℓ.2.2)
  · rw [ite_eq_left hag] at hm
    by_cases hsd : sd.val = sf.val
    · left
      obtain ⟨Z, hZ⟩ := hF hsd ℓ.2.1 hc.1
      rw [hO] at hZ
      refine ⟨Z, ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (R.selAt laws [y, y'] (readsPos [y, y'] ℓ.2.2)), hm, hZ]
    · right
      have hk := hK hsd ℓ.2.1 hc.1
      rw [hO] at hk
      rw [← Matrix.mul_assoc, hm, hk]
  · rw [ite_eq_right hag] at hm
    right
    rw [← Matrix.mul_assoc, hm, Matrix.zero_mul]

/-- **A read cup covers or kills the summed readers at its two ends** (Lemma 14.51, the cup of a numbered letter): for
a cup `cupT : [] → [y, y']` whose readers at the slots `sf`, `sd` factor through it when `sd = sf` and kill it
otherwise, the cup followed by the readers of its two legs, at a consistent label, either covers the summed readers of
the selected words with `y` at `sf` and `y'` at `sd` (a right inverse on them) or is killed by them: covered when the
slots read by the readers are `sf`, `sd` and `sd = sf`, killed otherwise. -/
theorem readCupT_range_or_kill {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hF : sd.val = sf.val → FactorProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (hK : sd.val ≠ sf.val → KillProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ) :
    (∃ Z : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) *
          (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ * Z) =
        R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y'])) ∨
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) *
        R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ = 0 := by
  classical
  set pF : ℕ → ℕ := fun k => if k = 0 then sf.val else sd.val with hpF
  have hpos : ∀ s : SelOver R [y, y'], EndSelP y y' sf sd [y, y'] s → R.Agree [y, y'] (R.posOf s.1) pF := by
    rintro s ⟨σ, hσ⟩ k hk
    have hlen : σ.length = 0 := by
      have h2 := congrArg List.length s.2
      rw [hσ] at h2
      simp only [SelWord.letters, List.map_cons, List.map_append, List.length_cons, List.length_append,
        List.length_map, List.length_nil] at h2
      omega
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    rcases k with _ | _ | k
    · simp [RecordDatum.posOf, hσ, hpF]
    · simp [RecordDatum.posOf, hσ, hpF]
    · simp at hk
  have hmul : ∀ q : ℕ → ℕ, R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) * R.selAt laws [y, y'] q =
      if R.Agree [y, y'] pF q then R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) else 0 := by
    intro q
    simp only [RecordDatum.selOn, Finset.sum_mul, ite_mul, zero_mul]
    split_ifs with hq
    · refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hs
      · rw [R.selAt_mul laws, ite_eq_left]
        intro k hk
        exact (hpos s hs k hk).trans (hq k hk)
      · rfl
    · refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with hs
      · rw [R.selAt_mul laws, ite_eq_right]
        intro h
        exact hq fun k hk => ((hpos s hs k hk).symm.trans (h k hk))
      · rfl
  have hself : R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) * R.selAt laws [y, y'] pF =
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) := by
    rw [hmul]
    exact ite_eq_left fun _ _ => rfl
  have hO : R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) = R.selAt laws [y, y'] pF :=
    selAtO_pair_some_some laws y y' sf.val sd.val
  have hU := R.unitOf_comp laws cupT _ ℓ hc
  rw [unitOf_readsOn laws [y, y'] ℓ.2.2 hc.2.1] at hU
  rw [hU]
  by_cases hag : R.Agree [y, y'] pF (readsPos [y, y'] ℓ.2.2)
  · have hsr : R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) * R.selAt laws [y, y'] (readsPos [y, y'] ℓ.2.2) =
        R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) := by
      rw [hmul]
      exact ite_eq_left hag
    by_cases hsd : sd.val = sf.val
    · left
      obtain ⟨Z, hZ⟩ := hF hsd ℓ.2.1 hc.1
      refine ⟨Z, ?_⟩
      rw [hO] at hZ
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hsr, ← hself, Matrix.mul_assoc, hZ]
    · right
      have hk := hK hsd ℓ.2.1 hc.1
      rw [hO] at hk
      rw [← Matrix.mul_assoc, hsr, ← hself, Matrix.mul_assoc, hk, Matrix.mul_zero]
  · right
    rw [← Matrix.mul_assoc, hmul, (ite_eq_right hag : (if R.Agree [y, y'] pF (readsPos [y, y'] ℓ.2.2) then
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) else 0) = 0), Matrix.zero_mul]


/-- The summed readers of the selected words of two letters at the slots `sf`, `sd` absorb the readers at those
slots. -/
theorem selOn_endSelP_pair_mul {y y' : Fin R.letters} (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y')) :
    R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) * R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) =
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) := by
  refine R.selOn_mul_selAtO laws _ _ _ ?_
  rintro s ⟨σ, hσ⟩ k hk
  have hlen : σ.length = 0 := by
    have h2 := congrArg List.length s.2
    rw [hσ] at h2
    simp only [SelWord.letters, List.map_cons, List.map_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil] at h2
    omega
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  right
  rcases k with _ | _ | k
  · simp [RecordDatum.posOf, hσ, optPos]
  · simp [RecordDatum.posOf, hσ, optPos]
  · simp at hk

/-- **The gate of a wrap by one letter with the empty port at the typed datum**: a read cup beside the empty identity,
followed by the identities of the letter and its dual. -/
abbrev readCupGateT {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y']) : Expr R.signature [] [y, y'] :=
  Expr.comp (Expr.tensor (Expr.id (S := R.signature) []) (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (Expr.tensor (Expr.id (S := R.signature) [y]) (Expr.id (S := R.signature) [y']))

/-- **The gate of a wrap by one letter with the empty port covers or kills the summed readers at its two ends**, at
the typed datum: the read cup beside the empty identity, followed by the identities of the letter and its dual. -/
theorem readCupGateT_range_or_kill {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hF : sd.val = sf.val → FactorProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (hK : sd.val ≠ sf.val → KillProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (readCupGateT cupT))
    (hc : R.ConsistentNode laws (readCupGateT cupT) ℓ) :
    (∃ Z : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) *
          (R.unitOf laws (readCupGateT cupT) ℓ * Z) =
        R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y'])) ∨
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) *
        R.unitOf laws (readCupGateT cupT) ℓ = 0 := by
  have hU := R.unitOf_comp laws _ _ ℓ hc
  have h2 : R.unitOf laws (Expr.tensor (Expr.id [y]) (Expr.id (S := R.signature) [y'])) ℓ.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [y] _ ℓ.2.2 hc.2.1, R.unitOf_id laws [y'] _ hc.2.1.2.1, passOnR_one]
    exact Matrix.submatrix_one_equiv _
  rw [h2, Matrix.one_mul] at hU
  rw [hU, ← selOn_endSelP_pair_mul laws sf sd]
  have hp : R.appendPosO [] (fun _ => none) (optPos [some sf.val, some sd.val]) =
      optPos [some sf.val, some sd.val] := by
    funext k
    simp [RecordDatum.appendPosO]
  rcases readCupT_rangeO_or_kill laws cupT sf sd hF hK ℓ.2.1.2.2 hc.1.2.1 with ⟨Z, hZ⟩ | hk
  · left
    obtain ⟨Z', hZ'⟩ := R.exists_factor_sel_tensor_id_left laws [] _ ℓ.2.1 hc.1 _ ⟨Z, hZ⟩
    rw [hp] at hZ'
    exact ⟨Z', by rw [Matrix.mul_assoc]; erw [hZ']; rfl⟩
  · right
    have hk' := R.kill_sel_tensor_id_left laws [] _ ℓ.2.1 hc.1 _ hk
    rw [hp] at hk'
    rw [Matrix.mul_assoc]; erw [hk', Matrix.mul_zero]
end ReadCup
end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The read cup of a letter** of the expansion: its genuine cup followed by the readers of its two legs. -/
abbrev plusRC (x : Letter) :
    OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)] :=
  readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]

/-- **The expansion of a wrap by one letter with the empty port** round the expansion `ed` of the wrapped disc: the
read cup of the letter beside the empty identity, the identities of the letter and its dual, and the identities of the
two ends of the letter around `ed`. -/
abbrev plusWrap1E (x : Letter) {vd : List (Fin (plusRD X R ex).letters)} (ed : OExpr (plusRD X R ex).signature [] vd) :
    OExpr (plusRD X R ex).signature [] ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (Expr.tensor (Expr.id []) (plusRC X R ex x))
    (Expr.comp (Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.id [plusLo X R ex (dualLetter x)]) :
        OExpr (plusRD X R ex).signature [plusLo X R ex x, plusLo X R ex (dualLetter x)]
          ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])))
      (Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.tensor ed (Expr.id [plusLo X R ex (dualLetter x)]))))

/-- The first arm of the gate of a wrap by one letter, in the signature with mirrors: the read cup of the letter
beside the empty identity. -/
abbrev plusWrap1G₁ (x : Letter) :
    Expr (plusRD X R ex).withMirrors.signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)] :=
  Expr.tensor (Expr.id []) ((plusRD X R ex).toMirrors (plusRC X R ex x))

/-- The second arm of the gate of a wrap by one letter, in the signature with mirrors: the identities of the letter
and its dual. -/
abbrev plusWrap1G₂ (x : Letter) :
    Expr (plusRD X R ex).withMirrors.signature [plusLo X R ex x, plusLo X R ex (dualLetter x)]
      ([plusLo X R ex x] ++ ([] ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.id [plusLo X R ex (dualLetter x)])

/-- **The expansion of a wrap by one letter in the signature with mirrors**: the two arms of the gate, then the
identities of the two ends of the letter around the wrapped disc. -/
abbrev plusWrap1EM (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) :
    Expr (plusRD X R ex).withMirrors.signature [] ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (plusWrap1G₁ X R ex x) (Expr.comp (plusWrap1G₂ X R ex x)
    (Expr.tensor (Expr.id [plusLo X R ex x])
      (Expr.tensor ((plusRD X R ex).toMirrors ed) (Expr.id [plusLo X R ex (dualLetter x)]))))

/-- The expansion of a wrap by one letter read in the signature with mirrors. -/
theorem toMirrors_plusWrap1E (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) :
    (plusRD X R ex).toMirrors (plusWrap1E X R ex x ed) = plusWrap1EM X R ex x ed :=
  rfl

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

omit [Nonempty (Fin q)] [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The expansion of the identity of a port whose letters are `w`. -/
theorem expandVars_identity_of {n : ℕ} {S : CouponSignature n} {Xe : CompressedExpansion S} {wp : WordProgram}
    (p : ℕ × Bool) {w : List (Fin n)} (hw : (portWordAt wp p).map Xe.letterOf = w) :
    CExpr.expandVars Xe wp (.identity p) = some (⟨w, w, Expr.id w⟩, []) := by
  subst hw
  rfl

set_option maxHeartbeats 4000000 in
/-- **The expansion of a wrap (C2) by one letter with the empty port and no crossing**: the wrapped disc expands to
an expression `ed` from the empty word, and the wrap expands to `plusWrap1E x ed`. -/
theorem plusWrap1_expand (x : Letter) (hx : x ∈ Cat.letters) (hx' : dualLetter x ∈ Cat.letters)
    (d : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)))
    {u v : List (Fin (plusRD X R ex).letters)} {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap [] [x] (.ident [x]) d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin (plusRD X R ex).letters)) (ed : OExpr (plusRD X R ex).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨[], vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) = ⟨[], _, plusWrap1E X R ex x ed⟩ := by
  have hT : flatten Cat ws ((Disc.wrap [] [x] (.ident [x]) d).term (plusKinds Cat ws)) =
      .comp (.tensor (.identity (Cat.emptyAddr ws, false)) (.cup (Cat.leafAddr ws x, false)))
        (.comp (.tensor (.identity (Cat.leafAddr ws x, false)) (.identity (Cat.leafAddr ws (dualLetter x), false)))
          (.tensor (.identity (Cat.leafAddr ws x, false))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (.identity (Cat.leafAddr ws (dualLetter x), false))))) := rfl
  rw [hT] at he
  have hE : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map (plusX X R ex).letterOf = [] := by
    simp [portWordAt, PlusCatalogue.word_emptyAddr]
  have hLx : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, false) = [x] := by
    simp [portWordAt, PlusCatalogue.word_leafAddr Cat ws x hx]
  have hLd : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (dualLetter x), false) = [dualLetter x] := by
    simp [portWordAt, PlusCatalogue.word_leafAddr Cat ws (dualLetter x) hx']
  have iE := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) _ hE
  have iX := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws x, false)
    (w := [plusLo X R ex x]) (by rw [hLx]; rfl)
  have iD := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws)
    (Cat.leafAddr ws (dualLetter x), false) (w := [plusLo X R ex (dualLetter x)]) (by rw [hLd]; rfl)
  have hcup : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (.cup (Cat.leafAddr ws x, false)) =
      some (⟨[], [plusLo X R ex x, plusLo X R ex (dualLetter x)], plusRC X R ex x⟩, []) := by
    simp only [CExpr.expandVars]
    rw [hLx]
    rfl
  obtain ⟨u₁, m₁, w₁, eA, eR, pA, pR, hA, hR, -, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, -, -⟩ := expandVars_comp_inv hR
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY, hET, -⟩ := expandVars_tensor_inv hTt
  obtain ⟨c₁, d₁, c₂, d₂, eB₁, eB₂, pB₁, pB₂, hB₁, hB₂, hEB, -⟩ := expandVars_tensor_inv hB
  erw [iX] at hI hB₁
  erw [iD] at hY hB₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY hB₁ hB₂
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hB₁
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hB₂
  have hW' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hEW
  have hT' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hET
  have hB' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.2.1) hEB
  simp only at hW' hT' hB'
  subst hT' hB'
  have hud : ud = [] := by
    have h := congrArg List.length hW'
    simp only [List.length_append, List.length_singleton] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hud
  refine ⟨vd, ed, pd, hd, ?_⟩
  have hfwd := expandVars_comp_of (expandVars_tensor_of iE hcup)
    (expandVars_comp_of (expandVars_tensor_of iX iD) (expandVars_tensor_of iX (expandVars_tensor_of hd iD)) rfl) rfl
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  rw [he'.1]
  rfl


/-- **The value of a wrap (C2) of `D⁺` by one letter with the empty port in the form of Rule 2** (Lemma 14.51): at
consistent labels `μ` in the signature with mirrors, the letters of the front being lines, the value at the station `c`
is `Ω` of the value of the wrapped disc (at its labels `μ.2.2.2.2.2.2.2.1`, the part of `μ` at its position) at the
image `c₂` of `c` under the matching of the dual letter at the right end, `Ω` the map of the wrap with the gate
`plusWrap1G₁ x ; plusWrap1G₂ x`. -/
theorem plusWrap1_rule2 (x : Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrap1EM X R ex x ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrap1EM X R ex x ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (plusWrap1EM X R ex x ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c =
      wrapMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        ((plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
          (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1))
        ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)
        (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1) (plusLo X R ex x)
        (plusLo X R ex (dualLetter x)) [] i j c c₂
        (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
          c₂) :=
  stationRow_assoc_rule2 (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) ρ _ _ _ _ _ μ hc i j tX htX hl c c₂
    hc₂

end SymPlGH.Paper.Section14Record
